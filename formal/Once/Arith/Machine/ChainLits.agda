-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Machine.ChainLits — plan 0.159: a SigOp's chain reads its literal operands pointwise.
--
-- `Chain.chainSemL lim ls` reads the literal map `ls` only at operand positions
-- (`leafOf`'s `ainput`), so two maps that agree at every position give the
-- same chain. The emission decides a register SigOp at the literals it saw
-- (`VCode.Compile.Emit.litsM`), the flat machine's gate at the emitted
-- operands' (`Flat.litsOf`); `VCode.Emit.RegisterSigop.lits-agree` makes them
-- agree pointwise, and this makes an arch's `RegOps.inlineL` agree.
------------------------------------------------------------------------

module Once.Arith.Machine.ChainLits where

open import Data.Nat using (ℕ; _<ᵇ_)
open import Data.Integer using (+_; -[1+_])
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.Bool.Properties using (∧-assoc; ∧-identityʳ)
open import Data.List using (_∷_; []; _++_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; sym; trans)
open import Once.Arith.Type using (NInt; NFloat)
open import Once.Arith.Machine.Shape using (flat-off)
open import Once.Arith.Machine.IR using (MArithIR; alit; ainput; aadd; asub; amul; adiv; amod; aneg; acmp; afcmp)
open import Once.Arith.Machine.Chain using (leafOf; leafIn; chainOf; snoc; leafChain; chainSemL; cadd; csub; cmul; cdiv; crem; ccmp; Leaf; lword; limm; Chain; chain; safeL; safeLf; safeDiv)
open import Once.SigOp.Info using (SigOpSem; blockV; primV; ffiV; callsV; emitsV; haltsV)

leafOf-ext : ∀ {sh} lim (ls ls′ : ℕ → Maybe ℕ) → (∀ i → ls i ≡ ls′ i) → (e : MArithIR sh NInt) → leafOf lim ls e ≡ leafOf lim ls′ e
leafOf-ext lim ls ls′ q (ainput p)        = cong (leafIn lim (flat-off p)) (q (flat-off p))
leafOf-ext lim ls ls′ q (alit (+ n))      = refl
leafOf-ext lim ls ls′ q (alit (-[1+ n ])) = refl
leafOf-ext lim ls ls′ q (aadd x y)        = refl
leafOf-ext lim ls ls′ q (asub x y)        = refl
leafOf-ext lim ls ls′ q (amul x y)        = refl
leafOf-ext lim ls ls′ q (adiv x y)        = refl
leafOf-ext lim ls ls′ q (amod x y)        = refl
leafOf-ext lim ls ls′ q (aneg x)          = refl
leafOf-ext lim ls ls′ q (acmp o x y)      = refl
leafOf-ext lim ls ls′ q (afcmp o x y)     = refl

chainOf-ext : ∀ {sh} lim (ls ls′ : ℕ → Maybe ℕ) → (∀ i → ls i ≡ ls′ i) → (e : MArithIR sh NInt) → chainOf lim ls e ≡ chainOf lim ls′ e
chainOf-ext lim ls ls′ q (aadd x y)    = cong₂ (snoc cadd) (chainOf-ext lim ls ls′ q x) (leafOf-ext lim ls ls′ q y)
chainOf-ext lim ls ls′ q (asub x y)    = cong₂ (snoc csub) (chainOf-ext lim ls ls′ q x) (leafOf-ext lim ls ls′ q y)
chainOf-ext lim ls ls′ q (amul x y)    = cong₂ (snoc cmul) (chainOf-ext lim ls ls′ q x) (leafOf-ext lim ls ls′ q y)
chainOf-ext lim ls ls′ q (adiv x y)    = cong₂ (snoc cdiv) (chainOf-ext lim ls ls′ q x) (leafOf-ext lim ls ls′ q y)
chainOf-ext lim ls ls′ q (amod x y)    = cong₂ (snoc crem) (chainOf-ext lim ls ls′ q x) (leafOf-ext lim ls ls′ q y)
chainOf-ext lim ls ls′ q (acmp o x y)  = cong₂ (snoc (ccmp o)) (chainOf-ext lim ls ls′ q x) (leafOf-ext lim ls ls′ q y)
chainOf-ext lim ls ls′ q (alit z)      = cong leafChain (leafOf-ext lim ls ls′ q (alit z))
chainOf-ext lim ls ls′ q (ainput p)    = cong leafChain (leafOf-ext lim ls ls′ q (ainput p))
chainOf-ext lim ls ls′ q (aneg x)      = cong leafChain (leafOf-ext lim ls ls′ q (aneg x))
chainOf-ext lim ls ls′ q (afcmp o x y) = cong leafChain (leafOf-ext lim ls ls′ q (afcmp o x y))

-- ★ a SigOp's chain, at two literal maps that agree at every operand position
chainSemL-ext : ∀ {A B} lim (ls ls′ : ℕ → Maybe ℕ) → (∀ i → ls i ≡ ls′ i) → (s : SigOpSem A B) → chainSemL lim ls s ≡ chainSemL lim ls′ s
chainSemL-ext lim ls ls′ q (blockV {n = NInt} e a b)   = chainOf-ext lim ls ls′ q e
chainSemL-ext lim ls ls′ q (blockV {n = NFloat} e a b) = refl
chainSemL-ext lim ls ls′ q (primV x)                    = refl
chainSemL-ext lim ls ls′ q ffiV                         = refl
chainSemL-ext lim ls ls′ q callsV                       = refl
chainSemL-ext lim ls ls′ q (emitsV b)                   = refl
chainSemL-ext lim ls ls′ q (haltsV b)                   = refl

------------------------------------------------------------------------
-- (0.159 build-proto, task 2b) folding literal operands in keeps a chain safe: a literal operand becomes a literal
-- leaf, so a divisor that was a literal stays one (`safeDiv` at no literals ⇒ at any). An arch whose gate reads
-- `inline ∨ inlineL` (`FrameSemantics.fs-rsig`) so computes the chain its lowering emits.

private
  ∧-true : ∀ {a b} → (a ∧ b) ≡ true → (a ≡ true) × (b ≡ true)
  ∧-true {true} {true} _ = refl , refl

  safeL-snoc : ∀ r x → safeL (r ++ x ∷ []) ≡ safeL r ∧ safeL (x ∷ [])
  safeL-snoc []                 x = refl
  safeL-snoc ((cdiv , l) ∷ r)   x = trans (cong (safeLf l ∧_) (safeL-snoc r x)) (sym (∧-assoc (safeLf l) (safeL r) _))
  safeL-snoc ((crem , l) ∷ r)   x = trans (cong (safeLf l ∧_) (safeL-snoc r x)) (sym (∧-assoc (safeLf l) (safeL r) _))
  safeL-snoc ((cadd , l) ∷ r)   x = safeL-snoc r x
  safeL-snoc ((csub , l) ∷ r)   x = safeL-snoc r x
  safeL-snoc ((cmul , l) ∷ r)   x = safeL-snoc r x
  safeL-snoc ((ccmp o , l) ∷ r) x = safeL-snoc r x

  -- the leaf (chain) at no literals, against the one at `ls`: it exists there too, and safe where it was
  LfR : Maybe Leaf → Maybe Leaf → Set
  LfR nothing  _         = ⊤
  LfR (just l) nothing   = ⊥
  LfR (just l) (just l′) = safeLf l ≡ true → safeLf l′ ≡ true

  ChR : Maybe Chain → Maybe Chain → Set
  ChR nothing               _                   = ⊤
  ChR (just c)              nothing             = ⊥
  ChR (just (chain f os))   (just (chain g os′)) = safeL os ≡ true → safeL os′ ≡ true

  lf-refl : ∀ m → LfR m m
  lf-refl nothing  = tt
  lf-refl (just l) = λ h → h

  lf-in : ∀ i (b : Bool) n → LfR (just (lword i)) (if b then just (limm n) else just (lword i))
  lf-in i true  n = λ ()
  lf-in i false n = λ ()

  lf-input : ∀ (lim i : ℕ) (m : Maybe ℕ) → LfR (leafIn lim i nothing) (leafIn lim i m)
  lf-input lim i nothing  = λ ()
  lf-input lim i (just n) = lf-in i (n <ᵇ lim) n

  leafOf-mono : ∀ {sh} lim (ls : ℕ → Maybe ℕ) (e : MArithIR sh NInt) → LfR (leafOf lim (λ _ → nothing) e) (leafOf lim ls e)
  leafOf-mono lim ls (ainput p)        = lf-input lim (flat-off p) (ls (flat-off p))
  leafOf-mono {sh} lim ls (alit (+ n)) = lf-refl (leafOf {sh} lim ls (alit (+ n)))
  leafOf-mono lim ls (alit (-[1+ n ])) = tt
  leafOf-mono lim ls (aadd x y)        = tt
  leafOf-mono lim ls (asub x y)        = tt
  leafOf-mono lim ls (amul x y)        = tt
  leafOf-mono lim ls (adiv x y)        = tt
  leafOf-mono lim ls (amod x y)        = tt
  leafOf-mono lim ls (aneg x)          = tt
  leafOf-mono lim ls (acmp o x y)      = tt
  leafOf-mono lim ls (afcmp o x y)     = tt

  op-mono : ∀ o l l′ → (safeLf l ≡ true → safeLf l′ ≡ true) → safeL ((o , l) ∷ []) ≡ true → safeL ((o , l′) ∷ []) ≡ true
  op-mono cdiv     l l′ hl h = trans (∧-identityʳ _) (hl (trans (sym (∧-identityʳ _)) h))
  op-mono crem     l l′ hl h = trans (∧-identityʳ _) (hl (trans (sym (∧-identityʳ _)) h))
  op-mono cadd     l l′ hl h = refl
  op-mono csub     l l′ hl h = refl
  op-mono cmul     l l′ hl h = refl
  op-mono (ccmp c) l l′ hl h = refl

  snoc-mono : ∀ o mc mc′ ml ml′ → ChR mc mc′ → LfR ml ml′ → ChR (snoc o mc ml) (snoc o mc′ ml′)
  snoc-mono o nothing              mc′                  ml        ml′        hc hl = tt
  snoc-mono o (just (chain f r))   nothing              ml        ml′        () hl
  snoc-mono o (just (chain f r))   (just (chain g r′))  nothing   ml′        hc hl = tt
  snoc-mono o (just (chain f r))   (just (chain g r′))  (just l)  nothing    hc ()
  snoc-mono o (just (chain f r))   (just (chain g r′))  (just l)  (just l′)  hc hl h =
    let p = ∧-true (trans (sym (safeL-snoc r (o , l))) h)
    in trans (safeL-snoc r′ (o , l′)) (cong₂ _∧_ (hc (proj₁ p)) (op-mono o l l′ hl (proj₂ p)))

  leafChain-mono : ∀ ml ml′ → LfR ml ml′ → ChR (leafChain ml) (leafChain ml′)
  leafChain-mono nothing  ml′       h  = tt
  leafChain-mono (just l) nothing   ()
  leafChain-mono (just l) (just l′) h  = λ _ → refl

  chainOf-mono : ∀ {sh} lim (ls : ℕ → Maybe ℕ) (e : MArithIR sh NInt) → ChR (chainOf lim (λ _ → nothing) e) (chainOf lim ls e)
  chainOf-mono lim ls (aadd x y)    = snoc-mono cadd _ _ _ _ (chainOf-mono lim ls x) (leafOf-mono lim ls y)
  chainOf-mono lim ls (asub x y)    = snoc-mono csub _ _ _ _ (chainOf-mono lim ls x) (leafOf-mono lim ls y)
  chainOf-mono lim ls (amul x y)    = snoc-mono cmul _ _ _ _ (chainOf-mono lim ls x) (leafOf-mono lim ls y)
  chainOf-mono lim ls (adiv x y)    = snoc-mono cdiv _ _ _ _ (chainOf-mono lim ls x) (leafOf-mono lim ls y)
  chainOf-mono lim ls (amod x y)    = snoc-mono crem _ _ _ _ (chainOf-mono lim ls x) (leafOf-mono lim ls y)
  chainOf-mono lim ls (acmp o x y)  = snoc-mono (ccmp o) _ _ _ _ (chainOf-mono lim ls x) (leafOf-mono lim ls y)
  chainOf-mono {sh} lim ls (alit z)      = leafChain-mono _ _ (leafOf-mono {sh} lim ls (alit z))
  chainOf-mono {sh} lim ls (ainput p)    = leafChain-mono _ _ (leafOf-mono {sh} lim ls (ainput p))
  chainOf-mono lim ls (aneg x)      = tt
  chainOf-mono lim ls (afcmp o x y) = tt

  sd-mono : ∀ mc mc′ → ChR mc mc′ → safeDiv mc ≡ true → safeDiv mc′ ≡ true
  sd-mono nothing             mc′                 r  ()
  sd-mono (just (chain f os)) nothing             () h
  sd-mono (just (chain f os)) (just (chain g os′)) r h = r h

-- ★ safe at no literals, safe at any
safeDiv-mono : ∀ {A B} lim (ls : ℕ → Maybe ℕ) (s : SigOpSem A B) → safeDiv (chainSemL lim (λ _ → nothing) s) ≡ true → safeDiv (chainSemL lim ls s) ≡ true
safeDiv-mono lim ls (blockV {n = NInt} e a b)   h = sd-mono (chainOf lim (λ _ → nothing) e) (chainOf lim ls e) (chainOf-mono lim ls e) h
safeDiv-mono lim ls (blockV {n = NFloat} e a b) ()
safeDiv-mono lim ls (primV x)                    ()
safeDiv-mono lim ls ffiV                         ()
safeDiv-mono lim ls callsV                       ()
safeDiv-mono lim ls (emitsV b)                   ()
safeDiv-mono lim ls (haltsV b)                   ()

-- ★ (D917) a chain at no literals is one at any: an arch whose gate reads `inline ∨ inlineL` and needs no safe divisor
-- (riscv64: `div`/`rem` are total) so has the chain its lowering emits at the operands' literals
private
  ch-mono : ∀ mc mc′ → ChR mc mc′ → ∀ {c} → mc ≡ just c → Σ Chain (λ c′ → mc′ ≡ just c′)
  ch-mono (just (chain f os)) (just c′) r  refl = c′ , refl
  ch-mono (just (chain f os)) nothing   () refl
  ch-mono nothing             mc′       r  ()

chain-mono : ∀ {A B} lim (ls : ℕ → Maybe ℕ) (s : SigOpSem A B) {c} → chainSemL lim (λ _ → nothing) s ≡ just c
           → Σ Chain (λ c′ → chainSemL lim ls s ≡ just c′)
chain-mono lim ls (blockV {n = NInt} e a b)   h = ch-mono (chainOf lim (λ _ → nothing) e) (chainOf lim ls e) (chainOf-mono lim ls e) h
chain-mono lim ls (blockV {n = NFloat} e a b) ()
chain-mono lim ls (primV x)                    ()
chain-mono lim ls ffiV                         ()
chain-mono lim ls callsV                       ()
chain-mono lim ls (emitsV b)                   ()
chain-mono lim ls (haltsV b)                   ()
