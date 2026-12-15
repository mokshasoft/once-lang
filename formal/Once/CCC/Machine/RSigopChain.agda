-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Machine.RSigopChain — D643 (plan 0.159): a register SigOp's answer (`SMCore.rSigopVal`),
-- when the body is a chain (`Arith.Machine.Chain`), the target computes inline. ★ `rsig-chain`: on
-- operand words that decode, the answer is the chain on those words (`ChainSem.chainW`), with word
-- `i` read as the `Int` literal it holds. The arch proves its lowering leaves that word in the
-- answer's register. Arch-generic.
------------------------------------------------------------------------

module Once.CCC.Machine.RSigopChain where

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (+-assoc)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; sym; trans)
open import Once.Spec.Type using (Type; Base; b-Unit; b-Int; b-Float; b-*; ∅ₖ)
open import Once.Semantics.Machine using (module Value)
open Value using (⟦_⟧)
open import Once.Type using (fits-int; fits-float)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Machine.SMCore
  using (StoredValue; SV-Ptr; SV-Tag; SV-Lit; SV-Code; decodeWs; rSigopVal; ROpnd; ro-reg; ro-at; ro-lit; LocState; opndWord; opndWords; consW; ropndLits)
open import Once.SigOp.Info using (SigOpInfo; mk-info'; blockV; emitsV; haltsV; primV; ffiV; callsV; effect)
open import Once.Type using (fits-in-reg?)
open import Once.Arith.Type using (NInt; NFloat)
open import Once.Arith.Machine.Shape
  using (InputShape; shape-unit; shape-int; shape-float; shape-pair; shape-size; Path; here-int; go-fst; go-snd; flat-off)
open import Once.Arith.Machine.IR using (shape-as-type)
open import Once.Arith.Machine.Chain using (chainSem; chainSemL)
open import Once.Arith.Machine.ChainSem using (chainW; chain-sound; ChainOK; chainOf-ok; Lits)
open import Once.Arith.SigOp.BlockSem using (readLeafM)

-- word `i` of a list
wordAt : ∀ {FS} → List (StoredValue FS) → ℕ → Maybe (StoredValue FS)
wordAt []       i       = nothing
wordAt (w ∷ ws) zero    = just w
wordAt (w ∷ ws) (suc i) = wordAt ws i

private
  int-inv : ∀ {FS} (ws : List (StoredValue FS)) {a rest} → decodeWs b-Int ws ≡ just (a , rest)
          → ws ≡ SV-Lit fits-int a ∷ rest
  int-inv []                          ()
  int-inv (SV-Ptr _ ∷ ws)             ()
  int-inv (SV-Tag _ ∷ ws)             ()
  int-inv (SV-Lit fits-int v ∷ ws)    refl = refl
  int-inv (SV-Lit fits-float v ∷ ws)  ()
  int-inv (SV-Code _ ∷ ws)            ()

  flt-inv : ∀ {FS} (ws : List (StoredValue FS)) {a rest} → decodeWs b-Float ws ≡ just (a , rest)
          → ws ≡ SV-Lit fits-float a ∷ rest
  flt-inv []                          ()
  flt-inv (SV-Ptr _ ∷ ws)             ()
  flt-inv (SV-Tag _ ∷ ws)             ()
  flt-inv (SV-Lit fits-int v ∷ ws)    ()
  flt-inv (SV-Lit fits-float v ∷ ws)  refl = refl
  flt-inv (SV-Code _ ∷ ws)            ()

-- what decoding a shape's value tells: its `Int` leaf `p` is word `flat-off p`, and the words left
-- are those past the shape's
record Decoded {FS} (sh : InputShape) (ws : List (StoredValue FS)) (a : _) (rest : List (StoredValue FS)) : Set where
  field
    leaf : ∀ (p : Path sh NInt) → wordAt ws (flat-off p) ≡ just (SV-Lit fits-int (readLeafM p a))
    past : ∀ k → wordAt ws (shape-size sh + k) ≡ wordAt rest k

private
  pair-dec : ∀ {FS} {X Y : Type} (m : Maybe (⟦ X ⟧ × List (StoredValue FS))) (k : List (StoredValue FS) → Maybe (⟦ Y ⟧ × List (StoredValue FS)))
           → ∀ {x y rest} → Once.CCC.Machine.SMCore.decPair k m ≡ just ((x , y) , rest)
           → Data.Product.Σ (List (StoredValue FS)) (λ mid → (m ≡ just (x , mid)) × (k mid ≡ just (y , rest)))
  pair-dec (just (x′ , mid)) k {x} {y} {rest} e = mid , cong (λ z → just (z , mid)) (proj₁ (dec2 (k mid) e)) , proj₂ (dec2 (k mid) e)
    where
      dec2 : ∀ m₂ → Once.CCC.Machine.SMCore.decPair2 x′ m₂ ≡ just ((x , y) , rest) → (x′ ≡ x) × (m₂ ≡ just (y , rest))
      dec2 (just (y′ , r)) refl = refl , refl
      dec2 nothing ()
  pair-dec nothing k ()

decode-shape : ∀ {FS} sh (b : Base ∅ₖ (shape-as-type sh)) (ws : List (StoredValue FS)) {a rest}
             → decodeWs b ws ≡ just (a , rest) → Decoded sh ws a rest
decode-shape shape-unit b-Unit ws refl = record { leaf = λ () ; past = λ k → refl }
decode-shape shape-int b-Int ws e = sub (int-inv ws e)
  where
    sub : ∀ {a rest} → ws ≡ SV-Lit fits-int a ∷ rest → Decoded shape-int ws a rest
    sub refl = record { leaf = λ { here-int → refl } ; past = λ k → refl }
decode-shape shape-float b-Float ws e = sub (flt-inv ws e)
  where
    sub : ∀ {a rest} → ws ≡ SV-Lit fits-float a ∷ rest → Decoded shape-float ws a rest
    sub refl = record { leaf = λ () ; past = λ k → refl }
decode-shape (shape-pair l r) (b-* bl br) ws {x , y} {rest} e = go (pair-dec (decodeWs bl ws) (decodeWs br) e)
  where
    go : Data.Product.Σ _ (λ mid → (decodeWs bl ws ≡ just (x , mid)) × (decodeWs br mid ≡ just (y , rest)))
       → Decoded (shape-pair l r) ws (x , y) rest
    go (mid , el , er) = record
      { leaf = λ { (go-fst p) → Decoded.leaf DL p
                 ; (go-snd p) → trans (Decoded.past DL (flat-off p)) (Decoded.leaf DR p) }
      ; past = λ k → trans (cong (wordAt ws) (+-assoc (shape-size l) (shape-size r) k))
                           (trans (Decoded.past DL (shape-size r + k)) (Decoded.past DR k)) }
      where
        DL = decode-shape l bl ws el
        DR = decode-shape r br mid er

-- ★ a chain SigOp's answer, on operand words that decode: the chain on the words (`lv i`, word `i`'s
-- literal)
-- (task 2b) at the literal operands `ls` (a literal operand's word is that literal's, `Lits`)
rsig-chainL : ∀ {FS : FrameSemantics} {A B} (si : SigOpInfo A B) lim ls {c} (ws : List (StoredValue FS)) {a rest} (lv : ℕ → _)
  → chainSemL lim ls (SigOpInfo.sem si) ≡ just c
  → decodeWs (SigOpInfo.baseA si) ws ≡ just (a , rest)
  → (∀ i {v} → wordAt ws i ≡ just (SV-Lit fits-int v) → lv i ≡ v)
  → Lits (fs-numerics FS) ls lv
  → rSigopVal si (effect si) (fits-in-reg? B) (just (a , rest)) ≡ SV-Lit fits-int (chainW (TargetNum.int-bits (fs-numerics FS)) lv c)
rsig-chainL {FS} (mk-info' n (blockV {sh} {NInt} e refl refl) bA cB) lim ls ws {a} lv ch dec L Ls =
  cong (SV-Lit fits-int) (sym (chain-sound (fs-numerics FS) lim ls e lv a
         (λ p → L (flat-off p) (Decoded.leaf (decode-shape sh bA ws dec) p)) Ls ch))
rsig-chainL (mk-info' n (blockV {n = NFloat} e eA eB) bA cB) lim ls ws lv () dec L Ls
rsig-chainL (mk-info' n (emitsV _) bA cB) lim ls ws lv () dec L Ls
rsig-chainL (mk-info' n (haltsV _) bA cB) lim ls ws lv () dec L Ls
rsig-chainL (mk-info' n (primV _)  bA cB) lim ls ws lv () dec L Ls
rsig-chainL (mk-info' n ffiV       bA cB) lim ls ws lv () dec L Ls
rsig-chainL (mk-info' n callsV     bA cB) lim ls ws lv () dec L Ls

rsig-chain : ∀ {FS : FrameSemantics} {A B} (si : SigOpInfo A B) lim {c} (ws : List (StoredValue FS)) {a rest} (lv : ℕ → _)
  → chainSem lim (SigOpInfo.sem si) ≡ just c
  → decodeWs (SigOpInfo.baseA si) ws ≡ just (a , rest)
  → (∀ i {v} → wordAt ws i ≡ just (SV-Lit fits-int v) → lv i ≡ v)
  → rSigopVal si (effect si) (fits-in-reg? B) (just (a , rest)) ≡ SV-Lit fits-int (chainW (TargetNum.int-bits (fs-numerics FS)) lv c)
rsig-chain si lim ws lv ch dec L = rsig-chainL si lim (λ _ → nothing) ws lv ch dec L (λ i n ())

------------------------------------------------------------------------
-- the words as literals: word `i`'s literal (`0` past them, or for a word that is not an `Int`)

litOf : ∀ {FS} → Maybe (StoredValue FS) → ℕ
litOf (just (SV-Lit fits-int v)) = v
{-# CATCHALL #-}
litOf _                          = 0

-- word `i` is the `Int` literal `litOf`
LitAt : ∀ {FS} → List (StoredValue FS) → ℕ → Set
LitAt ws i = wordAt ws i ≡ just (SV-Lit fits-int (litOf (wordAt ws i)))

-- ★ a chain SigOp's leaves, on words that decode, are `Int` literals
private
  lit-at : ∀ {FS} (ws : List (StoredValue FS)) {i v} → wordAt ws i ≡ just (SV-Lit fits-int v) → LitAt ws i
  lit-at ws D = trans D (cong (λ m → just (SV-Lit fits-int (litOf m))) (sym D))

rsig-leavesL : ∀ {FS : FrameSemantics} {A B} (si : SigOpInfo A B) lim ls {c} (ws : List (StoredValue FS)) {a rest}
  → chainSemL lim ls (SigOpInfo.sem si) ≡ just c
  → decodeWs (SigOpInfo.baseA si) ws ≡ just (a , rest)
  → ChainOK (LitAt ws) c
rsig-leavesL (mk-info' n (blockV {sh} {NInt} e refl refl) bA cB) lim ls ws {a} ch dec =
  chainOf-ok (LitAt ws) lim ls e (λ p → lit-at ws (Decoded.leaf (decode-shape sh bA ws dec) p)) ch
rsig-leavesL (mk-info' n (blockV {n = NFloat} e eA eB) bA cB) lim ls ws () dec
rsig-leavesL (mk-info' n (emitsV _) bA cB) lim ls ws () dec
rsig-leavesL (mk-info' n (haltsV _) bA cB) lim ls ws () dec
rsig-leavesL (mk-info' n (primV _)  bA cB) lim ls ws () dec
rsig-leavesL (mk-info' n ffiV       bA cB) lim ls ws () dec
rsig-leavesL (mk-info' n callsV     bA cB) lim ls ws () dec

rsig-leaves : ∀ {FS : FrameSemantics} {A B} (si : SigOpInfo A B) lim {c} (ws : List (StoredValue FS)) {a rest}
  → chainSem lim (SigOpInfo.sem si) ≡ just c
  → decodeWs (SigOpInfo.baseA si) ws ≡ just (a , rest)
  → ChainOK (LitAt ws) c
rsig-leaves si lim ws ch dec = rsig-leavesL si lim (λ _ → nothing) ws ch dec

-- ★ the answer, at the words' literals
rsig-chain-lit : ∀ {FS : FrameSemantics} {A B} (si : SigOpInfo A B) lim {c} (ws : List (StoredValue FS)) {a rest}
  → chainSem lim (SigOpInfo.sem si) ≡ just c
  → decodeWs (SigOpInfo.baseA si) ws ≡ just (a , rest)
  → rSigopVal si (effect si) (fits-in-reg? B) (just (a , rest))
    ≡ SV-Lit fits-int (chainW (TargetNum.int-bits (fs-numerics FS)) (λ i → litOf (wordAt ws i)) c)
rsig-chain-lit si lim ws ch dec = rsig-chain si lim ws (λ i → litOf (wordAt ws i)) ch dec (λ i e → cong litOf e)

------------------------------------------------------------------------
-- an operand's word: word `i` of the operands' is operand `i`'s

opAt : List ROpnd → ℕ → Maybe ROpnd
opAt []       i       = nothing
opAt (o ∷ os) zero    = just o
opAt (o ∷ os) (suc i) = opAt os i

private
  consW-inv : ∀ {FS} (mw : Maybe (StoredValue FS)) (mws : Maybe (List (StoredValue FS))) {ws}
            → consW mw mws ≡ just ws
            → Data.Product.Σ (StoredValue FS) (λ w → Data.Product.Σ (List (StoredValue FS)) (λ ws′ → (mw ≡ just w) × (mws ≡ just ws′) × (ws ≡ w ∷ ws′)))
  consW-inv (just w) (just ws′) refl = w , ws′ , refl , refl , refl
  consW-inv (just w) nothing ()
  consW-inv nothing  _       ()

words-at : ∀ {FS} (s : LocState FS) (as : List ROpnd) {ws} i {w} → opndWords s as ≡ just ws → wordAt ws i ≡ just w
         → Data.Product.Σ ROpnd (λ o → (opAt as i ≡ just o) × (opndWord s o ≡ just w))
words-at s []       i       refl ()
words-at s (o ∷ os) {ws} i {w} e wi = go (consW-inv (opndWord s o) (opndWords s os) e)
  where
    go : Data.Product.Σ (StoredValue _) (λ w₀ → Data.Product.Σ (List (StoredValue _)) (λ ws′ → (opndWord s o ≡ just w₀) × (opndWords s os ≡ just ws′) × (ws ≡ w₀ ∷ ws′)))
       → Data.Product.Σ ROpnd (λ o′ → (opAt (o ∷ os) i ≡ just o′) × (opndWord s o′ ≡ just w))
    go (w₀ , ws′ , eo , eos , refl) = at i wi
      where
        at : ∀ i → wordAt (w₀ ∷ ws′) i ≡ just w → Data.Product.Σ ROpnd (λ o′ → (opAt (o ∷ os) i ≡ just o′) × (opndWord s o′ ≡ just w))
        at zero    refl = o , refl , eo
        at (suc j) wj   = words-at s os j eos wj

------------------------------------------------------------------------
-- (task 2b) a literal operand's word is its literal at the target (`SMCore.opndWord`'s `ro-lit`), so the
-- words' literals are the operands' literals where those are known (`ChainSem.Lits`)

lits-words : ∀ {FS} (s : LocState FS) (as : List ROpnd) {ws} → opndWords s as ≡ just ws
           → Lits (fs-numerics FS) (ropndLits as) (λ i → litOf (wordAt ws i))

private
  lits-cons : ∀ {FS} (s : LocState FS) o os w ws′ → opndWord s o ≡ just w → opndWords s os ≡ just ws′
            → Lits (fs-numerics FS) (ropndLits (o ∷ os)) (λ i → litOf (wordAt (w ∷ ws′) i))
  lits-cons s (ro-lit m)  os w ws′ e₁   e₂ zero    n refl = cong litOf (sym e₁)
  lits-cons s (ro-reg r)  os w ws′ e₁   e₂ zero    n ()
  lits-cons s (ro-at r k) os w ws′ e₁   e₂ zero    n ()
  lits-cons s (ro-lit m)  os w ws′ e₁   e₂ (suc i) n q    = lits-words s os e₂ i n q
  lits-cons s (ro-reg r)  os w ws′ e₁   e₂ (suc i) n q    = lits-words s os e₂ i n q
  lits-cons s (ro-at r k) os w ws′ e₁   e₂ (suc i) n q    = lits-words s os e₂ i n q

  lits-at′ : ∀ {FS} (s : LocState FS) o os {ws}
           → Data.Product.Σ (StoredValue FS) (λ w → Data.Product.Σ (List (StoredValue FS)) (λ ws′ → (opndWord s o ≡ just w) × (opndWords s os ≡ just ws′) × (ws ≡ w ∷ ws′)))
           → Lits (fs-numerics FS) (ropndLits (o ∷ os)) (λ i → litOf (wordAt ws i))
  lits-at′ s o os (w , ws′ , e₁ , e₂ , refl) = lits-cons s o os w ws′ e₁ e₂

lits-words s []       refl i n ()
lits-words s (o ∷ os) e    = lits-at′ s o os (consW-inv (opndWord s o) (opndWords s os) e)
