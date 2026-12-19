-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.LabelSymInj — plan 0.146 B1.7 step 3 (D466): ★ A DEFINED
-- LABEL'S SYMBOL IS THE LABEL, when its owner reads back.
--
-- `LabelSymbols` reads a counter label's index off its symbol (the decimal
-- after the last `_`), which is all master's image needs: its counter labels
-- are numbered apart image-wide. The linear core's image numbers its jump
-- labels per block, apart by their OWNER (`Lower.jl j k`, owner `nameOf j`),
-- so here the whole label is read back: the index as before, then the rest
-- of the rendering — `.Lonce_` / `.L_thunk_`, the owner's symbol, its path —
-- whose owner symbol `once-symbol-path` gives back
-- (`SymbolInjective.once-symbol-path-injective`). A trampoline's own labels
-- carry the path `0` (`Emit.labOf (e-thunk ℓ)`), rendered `_0`: the mangling of
-- an empty name part, so the same injectivity keeps them off a block's (`g-sub`).
------------------------------------------------------------------------

module Once.Adequacy.LabelSymInj where

open import Data.Char using (Char)
open import Data.Nat.Base using (_≤_; s≤s)
open import Data.List.Base using (List; []; _∷_; _++_; map; length)
open import Data.List.Properties using (++-cancelˡ; ++-cancelʳ; ++-identityʳ; ++-assoc)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Unit.Base using (⊤)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.String using (String; toList) renaming (_++_ to _++ˢ_)
open import Data.String.Properties using (toList-injective)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Once.Postulates using (toList-++)
open import Once.Spec.Name using (CanonicalName; canonical; module CanonicalName)
open import Once.CCC.Label using (Label; once; callee; sigop; LabelId; mkLabelId; e-thunk; e-fn; labelSym; showLabelId; showPath; module LabelId)
open import Once.Target.Symbol using (once-symbol-path; once-prefix; mangle-component; showNat)
open import Once.Target.SymbolInjective using (once-symbol-path-injective)
open import Once.Adequacy.LabelSymbols using (DefL; d-once; d-callee; lid-shape; idx-of-once; idx-of-thunk; showNat-inj; once-head; thunk-head; cnt≢fn)

open CanonicalName using (parts)

------------------------------------------------------------------------
-- Labels whose owner reads back
------------------------------------------------------------------------

-- an owner's own label (no path), or its trampoline's (the path `0`, the owner of two parts)
data GoodId : LabelId → Set where
  g-own : ∀ {o i} → length (parts o) ≤ 2 → GoodId (mkLabelId o [] i)
  g-sub : ∀ {o i} → length (parts o) ≡ 2 → GoodId (mkLabelId o (0 ∷ []) i)

GoodL : Label → Set
GoodL (once n)             = GoodId n
GoodL (callee (e-thunk n)) = GoodId n
GoodL (callee (e-fn f))    = ⊤
GoodL (sigop _ _)          = ⊥

------------------------------------------------------------------------
-- A label id read back from its rendering behind a fixed prefix
------------------------------------------------------------------------

private
  ∷-tail : ∀ {a b : Char} {as bs : List Char} → a ∷ as ≡ b ∷ bs → as ≡ bs
  ∷-tail refl = refl

  ∷-head : ∀ {a b : Char} {as bs : List Char} → a ∷ as ≡ b ∷ bs → a ≡ b
  ∷-head refl = refl

  -- an owner's symbol, its path rendered behind it
  ren : LabelId → List Char
  ren n = toList (once-symbol-path (LabelId.owner n)) ++ toList (showPath (LabelId.path n))

  -- two parts' symbol with `_0` behind is the symbol of the parts and an empty one
  sub-name : ∀ a b → toList (once-symbol-path (canonical (a ∷ b ∷ []))) ++ ('_' ∷ '0' ∷ [])
                     ≡ toList (once-symbol-path (canonical (a ∷ b ∷ "" ∷ [])))
  sub-name a b =
    trans (cong (_++ ('_' ∷ '0' ∷ [])) (trans (toList-++ once-prefix (A ++ˢ "_" ++ˢ B)) (cong (toList once-prefix ++_) (in₂ B))))
      (trans (++-assoc (toList once-prefix) (toList A ++ '_' ∷ toList B) ('_' ∷ '0' ∷ []))
        (trans (cong (toList once-prefix ++_)
                 (trans (++-assoc (toList A) ('_' ∷ toList B) ('_' ∷ '0' ∷ []))
                   (trans (cong (λ z → toList A ++ '_' ∷ z) (sym (toList-++ B "_0"))) (sym (in₂ (B ++ˢ "_0"))))))
               (sym (toList-++ once-prefix (A ++ˢ "_" ++ˢ B ++ˢ "_0")))))
    where
      A B : String
      A = mangle-component a
      B = mangle-component b
      in₂ : ∀ t → toList (A ++ˢ "_" ++ˢ t) ≡ toList A ++ '_' ∷ toList t
      in₂ t = trans (toList-++ A ("_" ++ˢ t)) (cong (toList A ++_) (toList-++ "_" t))

  -- a trampoline's label is not an owner's own
  own≢sub : ∀ o o′ → length (parts o) ≤ 2 → length (parts o′) ≡ 2
          → toList (once-symbol-path o) ≢ toList (once-symbol-path o′) ++ ('_' ∷ '0' ∷ [])
  own≢sub o (canonical (a ∷ b ∷ [])) le two e =
    three≰2 (subst (λ c → length (parts c) ≤ 2)
                   (once-symbol-path-injective o (canonical (a ∷ b ∷ "" ∷ [])) (toList-injective _ _ (trans e (sub-name a b)))) le)
    where
      three≰2 : 3 ≤ 2 → ⊥
      three≰2 (s≤s (s≤s ()))

  -- the owner and path, off the rendering
  ren-inj : ∀ {n m} → GoodId n → GoodId m → ren n ≡ ren m → LabelId.idx n ≡ LabelId.idx m → n ≡ m
  ren-inj (g-own {o} {i} _) (g-own {o′} _) e refl =
    cong (λ x → mkLabelId x [] i)
         (once-symbol-path-injective o o′ (toList-injective _ _ (trans (sym (++-identityʳ _)) (trans e (++-identityʳ _)))))
  ren-inj (g-sub {o} {i} _) (g-sub {o′} _) e refl =
    cong (λ x → mkLabelId x (0 ∷ []) i) (once-symbol-path-injective o o′ (toList-injective _ _ (++-cancelʳ ('_' ∷ '0' ∷ []) _ _ e)))
  ren-inj (g-own {o} le) (g-sub {o′} two) e _ = ⊥-elim (own≢sub o o′ le two (trans (sym (++-identityʳ _)) e))
  ren-inj (g-sub {o} two) (g-own {o′} le) e _ = ⊥-elim (own≢sub o′ o le two (trans (sym (++-identityʳ _)) (sym e)))

lid-inj : ∀ (pre : String) (n m : LabelId) → GoodId n → GoodId m
        → toList (pre ++ˢ showLabelId n) ≡ toList (pre ++ˢ showLabelId m)
        → (last-eq : LabelId.idx n ≡ LabelId.idx m) → n ≡ m
lid-inj pre n m gn gm e q =
  ren-inj gn gm
    (++-cancelˡ (toList pre) _ _
      (++-cancelʳ ('_' ∷ toList (showNat (LabelId.idx n))) _ _
        (trans (sym (lid-shape pre n))
          (trans e (trans (lid-shape pre m) (cong (λ i → (toList pre ++ ren m) ++ '_' ∷ toList (showNat i)) (sym q)))))))
    q

private
  -- the index, from the last segment
  idx-once : ∀ n m → labelSym (once n) ≡ labelSym (once m) → LabelId.idx n ≡ LabelId.idx m
  idx-once n m e = showNat-inj (trans (sym (idx-of-once n)) (trans (cong (λ z → Once.Adequacy.LabelSymbols.last-seg (toList z)) e) (idx-of-once m)))

  idx-thunk : ∀ n m → labelSym (callee (e-thunk n)) ≡ labelSym (callee (e-thunk m)) → LabelId.idx n ≡ LabelId.idx m
  idx-thunk n m e = showNat-inj (trans (sym (idx-of-thunk n)) (trans (cong (λ z → Once.Adequacy.LabelSymbols.last-seg (toList z)) e) (idx-of-thunk m)))

  -- `.Lonce_…` is no `.L_thunk_…` (their third characters)
  once≢thunk : ∀ n m → labelSym (once n) ≢ labelSym (callee (e-thunk m))
  once≢thunk n m e =
    case′ (∷-head (∷-tail (∷-tail (trans (sym (toList-++ ".Lonce_" (showLabelId n))) (trans (cong toList e) (toList-++ ".L_thunk_" (showLabelId m)))))))
    where case′ : 'o' ≡ '_' → ⊥
          case′ ()

-- ★ two defined labels whose owners read back, with one symbol, are one label
sym-inj : ∀ {x y} → DefL x → DefL y → GoodL x → GoodL y → labelSym x ≡ labelSym y → x ≡ y
sym-inj {once n} {once m} d-once d-once gx gy e =
  cong once (lid-inj ".Lonce_" n m gx gy (cong toList e) (idx-once n m e))
sym-inj {once n} {callee (e-thunk m)} d-once d-callee gx gy e = ⊥-elim (once≢thunk n m e)
sym-inj {once n} {callee (e-fn f)} d-once d-callee gx gy e = ⊥-elim (cnt≢fn f (once-head n) e)
sym-inj {callee (e-thunk n)} {once m} d-callee d-once gx gy e = ⊥-elim (once≢thunk m n (sym e))
sym-inj {callee (e-thunk n)} {callee (e-thunk m)} d-callee d-callee gx gy e =
  cong (λ z → callee (e-thunk z)) (lid-inj ".L_thunk_" n m gx gy (cong toList e) (idx-thunk n m e))
sym-inj {callee (e-thunk n)} {callee (e-fn f)} d-callee d-callee gx gy e = ⊥-elim (cnt≢fn f (thunk-head n) e)
sym-inj {callee (e-fn f)} {once m} d-callee d-once gx gy e = ⊥-elim (cnt≢fn f (once-head m) (sym e))
sym-inj {callee (e-fn f)} {callee (e-thunk m)} d-callee d-callee gx gy e = ⊥-elim (cnt≢fn f (thunk-head m) (sym e))
sym-inj {callee (e-fn f)} {callee (e-fn g)} d-callee d-callee gx gy e =
  cong (λ z → callee (e-fn z)) (once-symbol-path-injective f g e)

-- …so distinct such labels have distinct symbols
syms-dst : ∀ {xs : List Label} → All DefL xs → All GoodL xs → AllPairs _≢_ xs → AllPairs _≢_ (map labelSym xs)
syms-dst []         []         []         = []
syms-dst (d ∷ ds) (g ∷ gs) (px ∷ pxs) = go d g ds gs px ∷ syms-dst ds gs pxs
  where
    go : ∀ {x ys} → DefL x → GoodL x → All DefL ys → All GoodL ys → All (x ≢_) ys → All (labelSym x ≢_) (map labelSym ys)
    go dx gx []         []         []         = []
    go dx gx (dy ∷ dys) (gy ∷ gys) (p ∷ ps) = (λ e → p (sym-inj dx dy gx gy e)) ∷ go dx gx dys gys ps
